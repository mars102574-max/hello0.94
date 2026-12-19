import Direct300.Schedule

namespace Direct300.S2726

def slice : Slice := ⟨9880363119, 9883818321, 31726836677, 31738481687, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215951 := by decide +kernel

def plan : Schedule 9880363119 9883818321 31726836677 31738481687 :=
  .leaf slice bounds.1

end Direct300.S2726
