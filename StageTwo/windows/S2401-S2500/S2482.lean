import Direct300.Schedule

namespace Direct300.S2482

def slice : Slice := ⟨9035530337, 9039000182, 28885454377, 28897099385, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216866 := by decide +kernel

def plan : Schedule 9035530337 9039000182 28885454377 28897099385 :=
  .leaf slice bounds.1

end Direct300.S2482
