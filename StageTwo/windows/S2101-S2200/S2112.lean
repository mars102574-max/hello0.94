import Direct300.Schedule

namespace Direct300.S2112

def slice : Slice := ⟨7747096041, 7750591382, 24576800889, 24588445896, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218459 := by decide +kernel

def plan : Schedule 7747096041 7750591382 24576800889 24588445896 :=
  .leaf slice bounds.1

end Direct300.S2112
