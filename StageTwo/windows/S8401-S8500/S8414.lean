import Direct300.Schedule

namespace Direct300.S8414

def slice : Slice := ⟨28962654533, 28965942457, 97959364635, 97971008584, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205496 := by decide +kernel

def plan : Schedule 28962654533 28965942457 97959364635 97971008584 :=
  .leaf slice bounds.1

end Direct300.S8414
