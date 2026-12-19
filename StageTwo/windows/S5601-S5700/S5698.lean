import Direct300.Schedule

namespace Direct300.S5698

def slice : Slice := ⟨19962015575, 19965359424, 66334398048, 66346041998, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208991 := by decide +kernel

def plan : Schedule 19962015575 19965359424 66334398048 66346041998 :=
  .leaf slice bounds.1

end Direct300.S5698
