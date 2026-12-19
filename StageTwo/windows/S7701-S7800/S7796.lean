import Direct300.Schedule

namespace Direct300.S7796

def slice : Slice := ⟨26927420421, 26930719147, 90763403900, 90775047852, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206171 := by decide +kernel

def plan : Schedule 26927420421 26930719147 90763403900 90775047852 :=
  .leaf slice bounds.1

end Direct300.S7796
