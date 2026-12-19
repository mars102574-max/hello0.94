import Direct300.Schedule

namespace Direct300.S4403

def slice : Slice := ⟨15608237915, 15611619789, 51255483570, 51267127517, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211368 := by decide +kernel

def plan : Schedule 15608237915 15611619789 51255483570 51267127517 :=
  .leaf slice bounds.1

end Direct300.S4403
