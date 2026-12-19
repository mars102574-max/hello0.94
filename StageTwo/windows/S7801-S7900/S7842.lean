import Direct300.Schedule

namespace Direct300.S7842

def slice : Slice := ⟨27079142966, 27082440855, 91299025576, 91310669523, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206119 := by decide +kernel

def plan : Schedule 27079142966 27082440855 91299025576 91310669523 :=
  .leaf slice bounds.1

end Direct300.S7842
