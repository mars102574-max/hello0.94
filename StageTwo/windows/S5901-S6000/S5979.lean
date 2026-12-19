import Direct300.Schedule

namespace Direct300.S5979

def slice : Slice := ⟨20900647624, 20903984466, 69606347832, 69617991782, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208553 := by decide +kernel

def plan : Schedule 20900647624 20903984466 69606347832 69617991782 :=
  .leaf slice bounds.1

end Direct300.S5979
