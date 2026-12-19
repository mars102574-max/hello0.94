import Direct300.Schedule

namespace Direct300.S5980

def slice : Slice := ⟨20903984466, 20907321283, 69617991782, 69629635728, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208552 := by decide +kernel

def plan : Schedule 20903984466 20907321283 69617991782 69629635728 :=
  .leaf slice bounds.1

end Direct300.S5980
