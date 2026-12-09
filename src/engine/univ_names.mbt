// Port of engine/univNames.ml: universe binders and printers of universes and
// qualities through the name table.

///|
/// UnivNames.universe_binders: the qualities and universes bound to user
/// names.
pub(all) struct UniverseBinders {
  qbinders : @sorted_map.SortedMap[String, @kernel.QVar]
  ubinders : @sorted_map.SortedMap[String, @kernel.Level]
}

///|
/// UnivNames.rev_binders
pub(all) struct RevBinders {
  qrev : @sorted_map.SortedMap[@kernel.QVar, String]
  urev : @sorted_map.SortedMap[@kernel.Level, String]
}

///|
/// UnivNames.empty_binders
pub let empty_binders : UniverseBinders = {
  qbinders: @sorted_map.SortedMap::empty(),
  ubinders: @sorted_map.SortedMap::empty(),
}

///|
/// UnivNames.empty_rev_binders
pub let empty_rev_binders : RevBinders = {
  qrev: @sorted_map.SortedMap::empty(),
  urev: @sorted_map.SortedMap::empty(),
}

///|
/// UnivNames.univ_name_list
pub(all) struct UnivNameList {
  qualities : Array[@lib.CAst[@kernel.Name]]
  ext_ql : Bool
  univlevels : Array[@lib.CAst[@kernel.Name]]
  ext_ul : Bool
}

///|
/// Sorts.Quality.printer
pub(all) struct QualityPrinter {
  prvar : (@kernel.QVar) -> @lib.Pp
  prglobal : (@kernel.QGlobal) -> @lib.Pp
}

///|
/// Sorts.Quality.raw_printer
pub let raw_quality_printer : QualityPrinter = {
  prvar: q => q.raw_pr(),
  prglobal: q => @lib.str(q.to_string()),
}

///|
/// Sorts.Quality.pr
pub fn pr_quality(prq : QualityPrinter, q : @kernel.Quality) -> @lib.Pp {
  match q {
    QVar(v) => (prq.prvar)(v)
    QConstant(QProp) => @lib.str("Prop")
    QConstant(QSProp) => @lib.str("SProp")
    QConstant(QType) => @lib.str("Type")
    QGlobal(g) => (prq.prglobal)(g)
  }
}

///|
/// Sorts.printer
pub(all) struct SortPrinter {
  prq : QualityPrinter
  pru : (@kernel.Level) -> @lib.Pp
}

///|
/// Sorts.raw_printer
pub let raw_sort_printer : SortPrinter = {
  prq: raw_quality_printer,
  pru: l => l.raw_pr(),
}

///|
/// Univ.Universe.pr
pub fn pr_universe(prl : (@kernel.Level) -> @lib.Pp, u : @kernel.Universe) -> @lib.Pp {
  let pe = (e : (@kernel.Level, Int32)) => if e.1 == 0 {
    prl(e.0)
  } else {
    prl(e.0) + @lib.str("+" + e.1.to_string())
  }
  if u.exprs.length() == 1 {
    pe(u.exprs[0])
  } else {
    let mut pp = @lib.str("max(")
    for i, e in u.exprs {
      if i > 0 {
        pp = pp + @lib.str(",")
      }
      pp = pp + pe(e)
    }
    pp + @lib.str(")")
  }
}

///|
/// Sorts.pr
pub fn pr_sort(prs : SortPrinter, s : @kernel.Sort) -> @lib.Pp {
  match s {
    SProp => @lib.str("SProp")
    Prop => @lib.str("Prop")
    Set => @lib.str("Set")
    Type(u) => @lib.str("Type@{") + pr_universe(prs.pru, u) + @lib.str("}")
    GSort(q, u) =>
      @lib.str("Type@{") +
      (prs.prq.prglobal)(q) +
      @lib.str(" | ") +
      pr_universe(prs.pru, u) +
      @lib.str("}")
    VSort(q, u) =>
      @lib.str("Type@{") +
      (prs.prq.prvar)(q) +
      @lib.str(" | ") +
      pr_universe(prs.pru, u) +
      @lib.str("}")
  }
}

///|
/// UnivNames.qualid_of_level
pub fn qualid_of_level(
  binders : UniverseBinders,
  l : @kernel.Level,
) -> @library.Qualid? {
  match l.name() {
    Some(qid) =>
      Some(
        @library.Nametab::shortest_qualid_of_universe(binders.ubinders, qid),
      ) catch {
        _ => None
      }
    None => None
  }
}

///|
/// UnivNames.pr_level_with_global_universes
pub fn pr_level_with_global_universes(
  binders? : UniverseBinders = empty_binders,
  l : @kernel.Level,
) -> @lib.Pp {
  match qualid_of_level(binders, l) {
    Some(qid) => @library.pr_qualid(qid)
    None => l.raw_pr()
  }
}

///|
/// UnivNames.qualid_of_quality
pub fn qualid_of_quality(
  binders : UniverseBinders,
  q : @kernel.Quality,
) -> @library.Qualid? {
  Some(
    @library.quality.shortest_qualid_gen(id => binders.qbinders.contains(id), q),
  ) catch {
    _ => None
  }
}

///|
/// UnivNames.pr_quality_with_global_universes
pub fn pr_quality_with_global_universes(
  binders? : UniverseBinders = empty_binders,
  q : @kernel.Quality,
) -> @lib.Pp {
  match qualid_of_quality(binders, q) {
    Some(qid) => @library.pr_qualid(qid)
    None => q.raw_pr()
  }
}

///|
/// UnivNames.quality_printer
pub fn quality_printer_of_binders(binders : UniverseBinders) -> QualityPrinter {
  {
    prvar: q => pr_quality_with_global_universes(binders~, QVar(q)),
    prglobal: q => pr_quality_with_global_universes(binders~, QGlobal(q)),
  }
}

///|
/// UnivNames.sort_printer
pub fn sort_printer_of_binders(binders : UniverseBinders) -> SortPrinter {
  {
    prq: quality_printer_of_binders(binders),
    pru: u => pr_level_with_global_universes(binders~, u),
  }
}
