import Direct300.Schedule

namespace Direct300.S5690

def slice : Slice := ⟨19935263859, 19938607914, 66241246452, 66252890404, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209004 := by decide +kernel

def plan : Schedule 19935263859 19938607914 66241246452 66252890404 :=
  .leaf slice bounds.1

end Direct300.S5690
