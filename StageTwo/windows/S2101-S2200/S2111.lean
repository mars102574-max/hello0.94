import Direct300.Schedule

namespace Direct300.S2111

def slice : Slice := ⟨7743600623, 7747096041, 24565155877, 24576800889, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218464 := by decide +kernel

def plan : Schedule 7743600623 7747096041 24565155877 24576800889 :=
  .leaf slice bounds.1

end Direct300.S2111
