import Direct300.Schedule

namespace Direct300.S7827

def slice : Slice := ⟨27029672444, 27032970606, 91124366332, 91136010283, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206136 := by decide +kernel

def plan : Schedule 27029672444 27032970606 91124366332 91136010283 :=
  .leaf slice bounds.1

end Direct300.S7827
