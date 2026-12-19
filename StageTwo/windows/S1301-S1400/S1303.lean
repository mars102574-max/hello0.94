import Direct300.Schedule

namespace Direct300.S1303

def slice : Slice := ⟨4890340030, 4893913893, 15155988262, 15167633271, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223367 := by decide +kernel

def plan : Schedule 4890340030 4893913893 15155988262 15167633271 :=
  .leaf slice bounds.1

end Direct300.S1303
