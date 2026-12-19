import Direct300.Schedule

namespace Direct300.S2748

def slice : Slice := ⟨9956364427, 9959818379, 31983026884, 31994671892, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215872 := by decide +kernel

def plan : Schedule 9956364427 9959818379 31983026884 31994671892 :=
  .leaf slice bounds.1

end Direct300.S2748
