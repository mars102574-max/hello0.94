import Direct300.Schedule

namespace Direct300.S1778

def slice : Slice := ⟨6575173506, 6578696445, 20687367737, 20699012750, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 220184 := by decide +kernel

def plan : Schedule 6575173506 6578696445 20687367737 20699012750 :=
  .leaf slice bounds.1

end Direct300.S1778
