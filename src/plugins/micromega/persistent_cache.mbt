// Port of plugins/micromega/persistent_cache.ml (+ persistent_cache.mli): a
// persistent hashtable, stored in a file (the caches .lia.cache,
// .nia.cache, .nra.cache, .csdp.cache of micromega).
//
// Deviations:
// - The functor [PHashtable (Key : HashedType)] is the generic struct
//   [PHashtable[K, V]] built from a [PCacheKey[K]] record ([Key.equal],
//   [Key.hash]); [open_in], [find], [add], [memo], [memo_cond] are its
//   functions ([PHashtable::open_in], ...). Keys and values must
//   implement [@clib.VoCodec].
// - File layout: as upstream, the magic number of compiled files
//   ([ObjFile.magic_number], "Coq!") and [pcache_version] as big-endian
//   32-bit integers, then the records: the hash of the key (big-endian
//   32-bit integer, [output_binary_int]) followed by the binding. The
//   binding is not a [Marshal] blob but a big-endian 32-bit length
//   followed by the [@clib.VoCodec] encoding of the pair (key, value)
//   (see PORTING.md, "Compiled libraries"); files written by OCaml Rocq
//   are therefore rejected ("invalid table format") and rewritten, as
//   upstream does with an incompatible cache.
// - No direct file I/O in MoonBit: files are read, written and appended
//   through the settable hook [set_pcache_file_system]. The default
//   has no file system: opening a cache fails, so [memo] calls the
//   function without caching (upstream's behaviour when the cache file
//   cannot be opened). The driver (src/topbin) installs a real one.
// - Locking ([do_under_lock]) is done by the file operations: the records
//   are appended, and read, under a [lockf] lock, as compilations running
//   at the same time in a directory share its caches.

///|
/// [pcache_version]: last PR that requires the regeneration of caches.
let pcache_version : Int32 = 15584

///|
/// The file operations used by the persistent caches.
pub(all) struct PCacheFileSystem {
  /// the contents of a file (created empty if it does not exist)
  read : (String) -> Bytes raise
  /// replace the contents of a file
  write : (String, Bytes) -> Unit raise
  /// append to a file (nothing is written if it cannot be locked)
  append : (String, Bytes) -> Unit raise
  /// [read_blob f pos]: the bytes after the length (big-endian, 32 bits) at
  /// [pos]; None if they are not all in the file, or it cannot be read
  read_blob : (String, Int32) -> Bytes?
}

///|
let pcache_fs : Ref[PCacheFileSystem] = Ref({
  read: f => raise Failure(f + ": no file system installed"),
  write: (f, _) => raise Failure(f + ": no file system installed"),
  append: (f, _) => raise Failure(f + ": no file system installed"),
  read_blob: (_, _) => None,
})

///|
/// Install the file operations of the persistent caches.
pub fn set_pcache_file_system(fs : PCacheFileSystem) -> Unit {
  pcache_fs.val = fs
}

///|
/// The installed file operations of the persistent caches (not upstream:
/// also used by the persistent caches of the rocq-micromega-plugin package,
/// src/plugins/micromega_plugin).
pub fn pcache_file_system() -> PCacheFileSystem {
  pcache_fs.val
}

///|
/// [Key : HashedType]
pub(all) struct PCacheKey[K] {
  equal : (K, K) -> Bool
  hash : (K) -> Int32
}

///|
/// ['a data]
priv struct PCacheData[K, V] {
  pos : Int32?
  mut obj : (K, V)?
}

///|
/// ['a t]
struct PHashtable[K, V] {
  key : PCacheKey[K]
  /// [Table]: a mapping key hash -> file position
  mut htbl : @sorted_map.SortedMap[Int32, @list.List[PCacheData[K, V]]]
  file : String
}

///|
/// [Table.add]
fn[K, V] pcache_table_add(
  h : Int32,
  pos : PCacheData[K, V],
  tab : @sorted_map.SortedMap[Int32, @list.List[PCacheData[K, V]]],
) -> @sorted_map.SortedMap[Int32, @list.List[PCacheData[K, V]]] {
  match tab.get(h) {
    Some(l) => tab.insert(h, l.prepend(pos))
    None => tab.insert(h, @list.List([pos]))
  }
}

///|
fn pcache_int32(n : Int32) -> Bytes {
  let b = FixedArray::make(4, b'\x00')
  b[0] = (n >> 24).to_byte()
  b[1] = (n >> 16).to_byte()
  b[2] = (n >> 8).to_byte()
  b[3] = n.to_byte()
  Bytes::from_array(b)
}

///|
/// [input_binary_int] at [pos] (None at the end of the data).
fn pcache_read_int32(data : Bytes, pos : Int32) -> Int32? {
  if pos + 4 > data.length() {
    return None
  }
  Some(
    (data[pos].to_int() << 24) |
    (data[pos + 1].to_int() << 16) |
    (data[pos + 2].to_int() << 8) |
    data[pos + 3].to_int(),
  )
}

///|
/// The table format is invalid.
priv suberror InvalidTableFormat

///|
/// [open_in f]: rebuild a table from the records stored in file [f].
pub fn[K, V] PHashtable::open_in(
  f : String,
  key : PCacheKey[K],
) -> PHashtable[K, V] raise {
  let data = (pcache_fs.val.read)(f)
  // [check_magic_number_and_version]
  let valid = pcache_read_int32(data, 0) == Some(@lib.obj_magic_number) &&
    pcache_read_int32(data, 4) == Some(pcache_version)
  // [xload]
  fn xload(table, pos : Int32) raise InvalidTableFormat {
    match pcache_read_int32(data, pos) {
      None =>
        if pos == data.length() {
          table
        } else {
          raise InvalidTableFormat
        }
      Some(hash) => {
        // [skip_blob]
        let len = match pcache_read_int32(data, pos + 4) {
          // [pos + 8 <= data.length()]: no overflow
          Some(len) if len >= 0 && len <= data.length() - pos - 8 => len
          _ => raise InvalidTableFormat
        }
        xload(
          pcache_table_add(hash, { pos: Some(pos + 4), obj: None, }, table),
          pos + 8 + len,
        )
      }
    }
  }

  let htbl = if valid {
    try xload(@sorted_map.SortedMap::empty(), 8) catch {
      InvalidTableFormat => None
    } noraise {
      t => Some(t)
    }
  } else {
    None
  }
  match htbl {
    Some(htbl) => { key, htbl, file: f, }
    None => {
      // invalid table format: start a new cache file
      (pcache_fs.val.write)(
        f,
        Bytes::from_array(
          [
            ..pcache_int32(@lib.obj_magic_number),
            ..pcache_int32(pcache_version),
          ],
        ),
      )
      { key, htbl: @sorted_map.SortedMap::empty(), file: f, }
    }
  }
}

///|
/// [add tbl key elem]: add the binding to the table and write it to the
/// file associated with the table.
pub fn[K : @clib.VoCodec, V : @clib.VoCodec] PHashtable::add(
  t : PHashtable[K, V],
  k : K,
  e : V,
) -> Unit raise {
  let h = (t.key.hash)(k) & 0x7FFFFFFF
  // [dump]
  let blob = @clib.vo_to_bytes((k, e))
  (pcache_fs.val.append)(
    t.file,
    Bytes::from_array(
      [..pcache_int32(h), ..pcache_int32(blob.length()), ..blob],
    ),
  )
  t.htbl = pcache_table_add(h, { pos: None, obj: Some((k, e)), }, t.htbl)
}

///|
/// [find]: the specification of [Hashtbl.find] ([@clib.NotFound]).
pub fn[K : @clib.VoCodec, V : @clib.VoCodec] PHashtable::find(
  t : PHashtable[K, V],
  k : K,
) -> V raise {
  let h = (t.key.hash)(k) & 0x7FFFFFFF
  let lpos = match t.htbl.get(h) {
    Some(l) => l
    None => raise @clib.NotFound
  }
  // first look for already live data
  for data in lpos {
    if data.obj is Some((kp, v)) && (t.key.equal)(k, kp) {
      return v
    }
  }
  // otherwise perform I/O and look at the disk cache
  let lpos = lpos.filter(data => data.obj is None)
  if lpos.is_empty() {
    raise @clib.NotFound
  }
  for data in lpos {
    match data.pos {
      None => ()
      Some(pos) => {
        guard (pcache_fs.val.read_blob)(t.file, pos) is Some(blob) else {
          continue
        }
        let (kp, v) : (K, V) = @clib.vo_of_bytes(blob) catch { _ => continue }
        if (t.key.equal)(k, kp) {
          // store the data in memory
          data.obj = Some((k, v))
          return v
        }
      }
    }
  }
  raise @clib.NotFound
}

///|
/// [memo cache f]: a memo function for [f] using the file [cache] as
/// persistent table (loaded when the function is first used).
pub fn[K : @clib.VoCodec, V : @clib.VoCodec] PHashtable::memo(
  cache : String,
  key : PCacheKey[K],
  f : (K) -> V raise,
) -> (K) -> V raise {
  let tbl : Ref[PHashtable[K, V]??] = Ref(None)
  x => {
    let t = match tbl.val {
      Some(t) => t
      None => {
        let t = Some(PHashtable::open_in(cache, key)) catch {
          e if @lib.CErrors::noncritical(e) => None
          e => raise e
        }
        tbl.val = Some(t)
        t
      }
    }
    match t {
      None => f(x)
      Some(tbl) =>
        PHashtable::find(tbl, x) catch {
          @clib.NotFound => {
            let res = f(x)
            PHashtable::add(tbl, x, res)
            res
          }
          e => raise e
        }
    }
  }
}

///|
/// [memo_cond cache cond f]: only use the cache if [cond k] holds for the
/// key [k].
pub fn[K : @clib.VoCodec, V : @clib.VoCodec] PHashtable::memo_cond(
  cache : String,
  key : PCacheKey[K],
  cond : (K) -> Bool raise,
  f : (K) -> V raise,
) -> (K) -> V raise {
  let tbl : Ref[PHashtable[K, V]??] = Ref(None)
  x => {
    let t = match tbl.val {
      Some(t) => t
      None => {
        let t = Some(PHashtable::open_in(cache, key)) catch {
          e if @lib.CErrors::noncritical(e) => None
          e => raise e
        }
        tbl.val = Some(t)
        t
      }
    }
    match t {
      None => f(x)
      Some(tbl) =>
        if cond(x) {
          PHashtable::find(tbl, x) catch {
            @clib.NotFound => {
              let res = f(x)
              PHashtable::add(tbl, x, res)
              res
            }
            e => raise e
          }
        } else {
          f(x)
        }
    }
  }
}
