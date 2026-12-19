import Direct300.Schedule

namespace Direct300.S8487

def slice : Slice := ⟨29202629061, 29205915767, 98809372940, 98821016891, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205420 := by decide +kernel

def plan : Schedule 29202629061 29205915767 98809372940 98821016891 :=
  .leaf slice bounds.1

end Direct300.S8487
