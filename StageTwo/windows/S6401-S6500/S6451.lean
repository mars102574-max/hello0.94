import Direct300.Schedule

namespace Direct300.S6451

def slice : Slice := ⟨22473010443, 22476336283, 75102291950, 75113935899, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207865 := by decide +kernel

def plan : Schedule 22473010443 22476336283 75102291950 75113935899 :=
  .leaf slice bounds.1

end Direct300.S6451
