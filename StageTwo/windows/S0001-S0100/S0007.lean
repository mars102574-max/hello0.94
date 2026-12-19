import Direct300.Schedule

namespace Direct300.S0007

def slice : Slice := ⟨31677148, 36309781, 72766203, 84196684, 11430481⟩

theorem bounds : slice.Valid ∧ slice.pages = 289540 := by decide +kernel

def plan : Schedule 31677148 36309781 72766203 84196684 :=
  .leaf slice bounds.1

end Direct300.S0007
