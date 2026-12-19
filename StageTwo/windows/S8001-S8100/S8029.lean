import Direct300.Schedule

namespace Direct300.S8029

def slice : Slice := ⟨27695536194, 27698830742, 93476444112, 93488088063, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205910 := by decide +kernel

def plan : Schedule 27695536194 27698830742 93476444112 93488088063 :=
  .leaf slice bounds.1

end Direct300.S8029
