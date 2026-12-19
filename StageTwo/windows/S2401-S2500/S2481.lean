import Direct300.Schedule

namespace Direct300.S2481

def slice : Slice := ⟨9032060428, 9035530337, 28873809368, 28885454377, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216870 := by decide +kernel

def plan : Schedule 9032060428 9035530337 28873809368 28885454377 :=
  .leaf slice bounds.1

end Direct300.S2481
