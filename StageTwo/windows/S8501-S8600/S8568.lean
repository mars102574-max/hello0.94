import Direct300.Schedule

namespace Direct300.S8568

def slice : Slice := ⟨29468798554, 29472083921, 99752532842, 99764176793, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205336 := by decide +kernel

def plan : Schedule 29468798554 29472083921 99752532842 99764176793 :=
  .leaf slice bounds.1

end Direct300.S8568
