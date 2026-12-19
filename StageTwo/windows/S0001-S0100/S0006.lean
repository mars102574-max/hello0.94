import Direct300.Schedule

namespace Direct300.S0006

def slice : Slice := ⟨27000000, 31677148, 61335722, 72766203, 11430481⟩

theorem bounds : slice.Valid ∧ slice.pages = 292322 := by decide +kernel

def plan : Schedule 27000000 31677148 61335722 72766203 :=
  .leaf slice bounds.1

end Direct300.S0006
