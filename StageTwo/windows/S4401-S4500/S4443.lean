import Direct300.Schedule

namespace Direct300.S4443

def slice : Slice := ⟨15743486563, 15746867089, 51721241545, 51732885493, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211283 := by decide +kernel

def plan : Schedule 15743486563 15746867089 51721241545 51732885493 :=
  .leaf slice bounds.1

end Direct300.S4443
