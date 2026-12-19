import Direct300.Schedule

namespace Direct300.S2878

def slice : Slice := ⟨10404911983, 10408358767, 33496878111, 33508523120, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215424 := by decide +kernel

def plan : Schedule 10404911983 10408358767 33496878111 33508523120 :=
  .leaf slice bounds.1

end Direct300.S2878
