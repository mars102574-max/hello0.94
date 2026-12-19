import Direct300.Schedule

namespace Direct300.S1292

def slice : Slice := ⟨4851019094, 4854594366, 15027893157, 15039538166, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223455 := by decide +kernel

def plan : Schedule 4851019094 4854594366 15027893157 15039538166 :=
  .leaf slice bounds.1

end Direct300.S1292
