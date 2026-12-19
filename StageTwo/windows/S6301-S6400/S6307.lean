import Direct300.Schedule

namespace Direct300.S6307

def slice : Slice := ⟨21993853975, 21997183077, 73425563236, 73437207187, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208069 := by decide +kernel

def plan : Schedule 21993853975 21997183077 73425563236 73437207187 :=
  .leaf slice bounds.1

end Direct300.S6307
