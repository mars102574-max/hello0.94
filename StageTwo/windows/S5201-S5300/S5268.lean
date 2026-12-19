import Direct300.Schedule

namespace Direct300.S5268

def slice : Slice := ⟨18521720803, 18525076136, 61327499802, 61339143753, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209709 := by decide +kernel

def plan : Schedule 18521720803 18525076136 61327499802 61339143753 :=
  .leaf slice bounds.1

end Direct300.S5268
