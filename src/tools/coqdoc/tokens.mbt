// Port of tools/coqdoc/tokens.ml (+ tokens.mli): the translation of
// tokens through a dictionary specific to the target language (a trie of
// bytes), and the sublexer buffering symbol characters.
//
// Deviations: [CharMap] is an immutable sorted map; [ttree_descend]
// returns an option instead of raising [Not_found]; [outfun] may raise
// (the Raw and Alectryon outputs install one raising [Failure]).

///|
priv struct TTree {
  node : String?
  branch : @sorted_map.SortedMap[Char, TTree]
}

///|
let empty_ttree : TTree = {
  node: None,
  branch: @sorted_map.SortedMap::empty(),
}

///|
fn ttree_add(ttree : TTree, str : String, translated : String) -> TTree {
  fn insert(tt : TTree, i : Int32) -> TTree {
    if i == str.length() {
      { node: Some(translated), branch: tt.branch, }
    } else {
      let c = bch(str, i)
      let br = match tt.branch.get(c) {
        Some(tt2) => tt.branch.remove(c).insert(c, insert(tt2, i + 1))
        None => {
          let tt2 = { node: None, branch: @sorted_map.SortedMap::empty(), }
          tt.branch.insert(c, insert(tt2, i + 1))
        }
      }
      { node: tt.node, branch: br, }
    }
  }

  insert(ttree, 0)
}

///|
/// Removes a string from a dictionary: returns an equal dictionary if the
/// word is not present.
fn ttree_remove(ttree : TTree, str : String) -> TTree {
  fn remove(tt : TTree, i : Int32) -> TTree {
    if i == str.length() {
      { node: None, branch: tt.branch, }
    } else {
      let c = bch(str, i)
      let br = match tt.branch.get(c) {
        Some(tt2) => tt.branch.remove(c).insert(c, remove(tt2, i + 1))
        None => tt.branch
      }
      { node: tt.node, branch: br, }
    }
  }

  remove(ttree, 0)
}

///|
fn ttree_descend(ttree : TTree, c : Char) -> TTree? {
  ttree.branch.get(c)
}

///|
fn ttree_find(ttree : TTree, str : String) -> TTree? {
  let mut tt = ttree
  for i in 0..<str.length() {
    match tt.branch.get(bch(str, i)) {
      Some(t) => tt = t
      None => return None
    }
  }
  Some(tt)
}

// Parameters of the translation automaton

///|
let token_tree : Ref[Ref[TTree]] = Ref(Ref(empty_ttree))

///|
let outfun : Ref[(Bool, Bool, IndexEntry?, String) -> Unit raise] = Ref((
  _,
  _,
  _,
  _,
) => raise Failure("outfun not initialized"))

// Translation automaton

///|
let buff : StringBuilder = StringBuilder()

///|
fn flush_buffer(
  was_symbolchar : Bool,
  tag : IndexEntry?,
  tok : String,
) -> Unit raise {
  let hastr = tok.length() != 0
  if hastr {
    (outfun.val)(false, was_symbolchar, tag, tok)
  }
  let b = buff.to_string()
  if b.length() != 0 {
    (outfun.val)(
      true,
      if hastr {
        !was_symbolchar
      } else {
        was_symbolchar
      },
      tag,
      b,
    )
  }
  buff.reset()
}

///|
priv enum SublexerState {
  Neutral
  Buffering(Bool, IndexEntry?, String, TTree)
}

///|
let translation_state : Ref[SublexerState] = Ref(Neutral)

///|
fn buffer_char(
  is_symbolchar : Bool,
  ctag : IndexEntry?,
  c : Char,
) -> Unit raise {
  let restart_buffering = () => {
    let tt = match ttree_descend(token_tree.val.val, c) {
      Some(tt) => tt
      None => empty_ttree
    }
    buff.write_char(c)
    Buffering(is_symbolchar, ctag, "", tt)
  }
  let st = match translation_state.val {
    Neutral => restart_buffering()
    Buffering(was_symbolchar, tag, translated, tt) =>
      if tag != ctag {
        // A strong tag comes from Rocq; if different Rocq tags
        // hence, we don't try to see the chars as part of a single token
        let translated = match tt.node {
          Some(tok) => {
            buff.reset()
            tok
          }
          None => translated
        }
        flush_buffer(was_symbolchar, tag, translated)
        restart_buffering()
      } else {
        // If we change the category of characters (symbol vs ident)
        // we accept this as a possible token cut point and remember the
        // translated token up to that point
        let translated = if is_symbolchar != was_symbolchar {
          match tt.node {
            Some(tok) => {
              buff.reset()
              tok
            }
            None => translated
          }
        } else {
          translated
        }
        // We try to make a significant token from the current
        // buffer and the new character
        match ttree_descend(tt, c) {
          Some(tt) => {
            buff.write_char(c)
            Buffering(is_symbolchar, ctag, translated, tt)
          }
          None =>
            // No existing translation for the given set of chars
            if is_symbolchar != was_symbolchar {
              // If we changed the category of character read, we accept it
              // as a possible cut point and restart looking for a translation
              flush_buffer(was_symbolchar, tag, translated)
              restart_buffering()
            } else {
              // If we did not change the category of character read, we do
              // not want to cut arbitrarily in the middle of the sequence of
              // symbol characters or identifier characters
              buff.write_char(c)
              Buffering(is_symbolchar, tag, translated, empty_ttree)
            }
        }
      }
  }
  translation_state.val = st
}

///|
fn output_tagged_ident_string(s : String) -> Unit raise {
  for i in 0..<s.length() {
    buffer_char(false, None, bch(s, i))
  }
}

///|
fn output_tagged_symbol_char(tag : IndexEntry?, c : Char) -> Unit raise {
  buffer_char(true, tag, c)
}

///|
fn flush_sublexer() -> Unit raise {
  match translation_state.val {
    Neutral => ()
    Buffering(was_symbolchar, tag, translated, tt) => {
      let translated = match tt.node {
        Some(tok) => {
          buff.reset()
          tok
        }
        None => translated
      }
      flush_buffer(was_symbolchar, tag, translated)
      translation_state.val = Neutral
    }
  }
}

///|
/// Translation not using the automaton.
fn translate(s : String) -> String? {
  match ttree_find(token_tree.val.val, s) {
    Some(tt) => tt.node
    None => None
  }
}
