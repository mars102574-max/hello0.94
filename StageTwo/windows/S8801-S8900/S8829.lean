import Direct300.Schedule

namespace Direct300.S8829

def slice : Slice := ⟨30325727194, 30329008337, 102791603639, 102803247586, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205072 := by decide +kernel

def plan : Schedule 30325727194 30329008337 102791603639 102803247586 :=
  .leaf slice bounds.1

end Direct300.S8829
