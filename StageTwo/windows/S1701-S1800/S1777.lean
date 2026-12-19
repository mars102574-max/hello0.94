import Direct300.Schedule

namespace Direct300.S1777

def slice : Slice := ⟨6571650477, 6575173506, 20675722729, 20687367737, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220190 := by decide +kernel

def plan : Schedule 6571650477 6575173506 20675722729 20687367737 :=
  .leaf slice bounds.1

end Direct300.S1777
