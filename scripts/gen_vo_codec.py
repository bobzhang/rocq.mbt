#!/usr/bin/env python3
"""Generate [@clib.VoCodec] implementations (the encoders/decoders of the
data stored in compiled libraries, .vo files) for MoonBit enums and structs.

Usage:
  scripts/gen_vo_codec.py PKG_DIR OUT_FILE TYPE [TYPE ...]

PKG_DIR is a package directory (e.g. src/kernel); OUT_FILE is written
(overwritten) with one `impl @clib.VoCodec for T` per TYPE, which must be an
enum, a struct or a tuple struct defined in a non-test .mbt file of PKG_DIR.
Constructors are encoded by their index in the declaration, then their
arguments in order; struct fields in declaration order. Only the names and
arities of constructors / fields are read: the field types must themselves
implement VoCodec (the compiler checks it). Types whose values need a smart
constructor (cached hashes, hash-consing, invariants) or contain closures
must be written by hand instead. Re-run the script after changing one of
the listed types; keep the list of types in a comment at the top of the
generated file (`// types: ...`), so that `--regen OUT_FILE` re-runs it:

  scripts/gen_vo_codec.py --regen src/kernel/vo_codec_gen.mbt
"""
import os
import re
import sys

HEADER_RE = re.compile(
    r'^(pub\(all\)\s+|pub\s+|priv\s+)?(enum|struct)\s+([A-Za-z_][A-Za-z0-9_]*)\s*(\[[^\]]*\])?\s*([({])',
    re.M)


def strip_comments(s):
    out = []
    i = 0
    n = len(s)
    in_str = False
    while i < n:
        c = s[i]
        if in_str:
            out.append(c)
            if c == '\\' and i + 1 < n:
                out.append(s[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            out.append(c)
            i += 1
            continue
        if s.startswith('//', i):
            j = s.find('\n', i)
            if j < 0:
                break
            i = j
            continue
        out.append(c)
        i += 1
    return ''.join(out)


def matching(s, i):
    """Index of the bracket closing the one at s[i]."""
    pairs = {'(': ')', '{': '}', '[': ']'}
    stack = [pairs[s[i]]]
    j = i + 1
    while j < len(s):
        c = s[j]
        if c in pairs:
            stack.append(pairs[c])
        elif c in ')}]':
            if c != stack[-1]:
                raise ValueError('unbalanced at %d' % j)
            stack.pop()
            if not stack:
                return j
        j += 1
    raise ValueError('unclosed bracket')


def split_top(s, seps):
    parts = []
    depth = 0
    cur = []
    for c in s:
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        if depth == 0 and c in seps:
            parts.append(''.join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append(''.join(cur))
    return [p.strip() for p in parts if p.strip()]


def type_params(tp):
    if not tp:
        return []
    inner = tp.strip()[1:-1]
    res = []
    for p in split_top(inner, ','):
        res.append(p.split(':')[0].strip())
    return res


def parse_args(argstr):
    """[(label or None)] for the arguments of a constructor."""
    res = []
    for a in split_top(argstr, ','):
        m = re.match(r'^(mut\s+)?([a-z_][A-Za-z0-9_]*)\s*~\s*:', a)
        if m:
            res.append(m.group(2))
        else:
            res.append(None)
    return res


def find_types(pkg):
    types = {}
    for fn in sorted(os.listdir(pkg)):
        if not fn.endswith('.mbt') or fn.endswith('_test.mbt'):
            continue
        if fn.startswith('vo_codec_gen'):
            continue
        src = strip_comments(open(os.path.join(pkg, fn)).read())
        for m in HEADER_RE.finditer(src):
            vis = (m.group(1) or '').strip()
            kind = m.group(2)
            name = m.group(3)
            tps = type_params(m.group(4))
            br = m.end(5) - 1
            close = matching(src, br)
            body = src[br + 1:close]
            if kind == 'enum':
                ctors = []
                for item in split_top(body, '\n;'):
                    item = item.strip().rstrip(',')
                    if not item or item.startswith('#'):
                        continue
                    mm = re.match(r'^([A-Z][A-Za-z0-9_]*)\s*(\(.*\))?\s*(=\s*\S+)?$', item, re.S)
                    if not mm:
                        raise ValueError('%s: cannot parse constructor %r of %s' % (fn, item, name))
                    args = parse_args(mm.group(2)[1:-1]) if mm.group(2) else []
                    ctors.append((mm.group(1), args))
                types[name] = ('enum', vis, tps, ctors, fn)
            elif src[br] == '(':
                n = len(split_top(body, ','))
                types[name] = ('tuple', vis, tps, n, fn)
            else:
                fields = []
                for item in split_top(body, '\n;,'):
                    item = item.strip()
                    if not item or item.startswith('#'):
                        continue
                    mm = re.match(r'^(priv\s+)?(mut\s+)?([a-z_][A-Za-z0-9_]*)\s*:', item)
                    if not mm:
                        raise ValueError('%s: cannot parse field %r of %s' % (fn, item, name))
                    fields.append(mm.group(3))
                types[name] = ('struct', vis, tps, fields, fn)
    return types


def gen(pkg, out, names):
    trait = 'VoCodec' if os.path.normpath(pkg).endswith('src/clib') else '@clib.VoCodec'
    dec = 'vo_decode' if trait == 'VoCodec' else '@clib.vo_decode'
    bad = 'vo_bad_tag' if trait == 'VoCodec' else '@clib.vo_bad_tag'
    enc = 'vo_encode' if trait == 'VoCodec' else '@clib.vo_encode'
    types = find_types(pkg)
    lines = [
        '// Generated by scripts/gen_vo_codec.py: encoders and decoders of the',
        '// types stored in compiled libraries (see src/clib/vo_codec.mbt). Do not',
        '// edit; re-run `python3 scripts/gen_vo_codec.py --regen %s`.' % out,
        '// pkg: %s' % pkg,
        '// types: %s' % ' '.join(names),
        '',
    ]
    for spec in names:
        extra = {}
        name = spec
        if '[' in spec:
            name = spec[:spec.index('[')]
            for b in spec[spec.index('[') + 1:-1].split(','):
                if ':' in b:
                    v, t = b.split(':', 1)
                    extra[v.strip()] = t.strip()
        if name not in types:
            raise SystemExit('type %s not found in %s' % (name, pkg))
        kind, vis, tps, data, fn = types[name]
        pub = '' if vis.startswith('priv') else 'pub '
        bounds = '[%s] ' % ', '.join(
            '%s : %s%s' % (t, trait, ' + ' + extra[t] if t in extra else '')
            for t in tps) if tps else ''
        ty = name + ('[%s]' % ', '.join(tps) if tps else '')
        if bounds:
            head = '%simpl%s %s for %s with ' % (pub, bounds[:-1], trait, ty)
        else:
            head = '%simpl %s for %s with ' % (pub, trait, ty)
        # encoder
        lines.append('///|')
        # an empty enum has no value to write: its writer is unused
        w = '_w' if kind == 'enum' and not data else 'w'
        lines.append(head + 'vo_encode(self, %s) {' % w)
        if kind == 'enum':
            if not data:
                lines.append('  match self {')
                lines.append('  }')
            else:
                lines.append('  match self {')
                for i, (c, args) in enumerate(data):
                    if not args:
                        lines.append('    %s::%s => w.tag(%d)' % (name, c, i))
                        continue
                    pats = []
                    vars_ = []
                    for j, lab in enumerate(args):
                        if lab:
                            pats.append('%s=a%d' % (lab, j))
                        else:
                            pats.append('a%d' % j)
                        vars_.append('a%d' % j)
                    lines.append('    %s::%s(%s) => {' % (name, c, ', '.join(pats)))
                    lines.append('      w.tag(%d)' % i)
                    for v in vars_:
                        lines.append('      %s(%s, w)' % (enc, v))
                    lines.append('    }')
                lines.append('  }')
        elif kind == 'tuple':
            if data == 0:
                # every value takes at least one byte (see VoReader::length)
                lines.append('  ignore(self)')
                lines.append('  %s((), w)' % enc)
            for j in range(data):
                lines.append('  %s(self.%d, w)' % (enc, j))
        else:
            if not data:
                # every value takes at least one byte (see VoReader::length)
                lines.append('  ignore(self)')
                lines.append('  %s((), w)' % enc)
            for f in data:
                lines.append('  %s(self.%s, w)' % (enc, f))
        lines.append('}')
        lines.append('')
        # decoder
        lines.append('///|')
        lines.append(head + 'vo_decode(r) {')
        if kind == 'enum':
            if not data:
                lines.append('  %s("%s", r.tag())' % (bad, name))
            else:
                lines.append('  match r.tag() {')
                for i, (c, args) in enumerate(data):
                    if not args:
                        lines.append('    %d => %s::%s' % (i, name, c))
                        continue
                    lines.append('    %d => {' % i)
                    for j in range(len(args)):
                        lines.append('      let a%d = %s(r)' % (j, dec))
                    vals = []
                    for j, lab in enumerate(args):
                        vals.append('%s=a%d' % (lab, j) if lab else 'a%d' % j)
                    lines.append('      %s::%s(%s)' % (name, c, ', '.join(vals)))
                    lines.append('    }')
                lines.append('    n => %s("%s", n)' % (bad, name))
                lines.append('  }')
        elif kind == 'tuple':
            for j in range(data):
                lines.append('  let a%d = %s(r)' % (j, dec))
            if data == 0:
                lines.append('  let _ : Unit = %s(r)' % dec)
            lines.append('  %s(%s)' % (name, ', '.join('a%d' % j for j in range(data))))
        else:
            for j, f in enumerate(data):
                lines.append('  let a%d = %s(r)' % (j, dec))
            if not data:
                lines.append('  let _ : Unit = %s(r)' % dec)
            lines.append('  %s::{ %s }' % (name, ', '.join('%s: a%d' % (f, j) for j, f in enumerate(data))))
        lines.append('}')
        lines.append('')
    with open(out, 'w') as f:
        f.write('\n'.join(lines))


def main():
    args = sys.argv[1:]
    if args and args[0] == '--regen':
        for out in args[1:]:
            pkg = None
            names = None
            for line in open(out):
                if line.startswith('// pkg: '):
                    pkg = line[len('// pkg: '):].strip()
                elif line.startswith('// types: '):
                    names = line[len('// types: '):].split()
            gen(pkg, out, names)
        return
    if len(args) < 3:
        print(__doc__)
        sys.exit(1)
    gen(args[0], args[1], args[2:])


if __name__ == '__main__':
    main()
