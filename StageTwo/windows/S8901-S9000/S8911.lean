import Direct300.Schedule

namespace Direct300.S8911

def slice : Slice := ⟨30594728241, 30598008085, 103746407489, 103758051438, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204991 := by decide +kernel

def plan : Schedule 30594728241 30598008085 103746407489 103758051438 :=
  .leaf slice bounds.1

end Direct300.S8911
