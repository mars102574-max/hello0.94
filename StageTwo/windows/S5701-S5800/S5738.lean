import Direct300.Schedule

namespace Direct300.S5738

def slice : Slice := ⟨20095749625, 20099092454, 66800156025, 66811799974, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208927 := by decide +kernel

def plan : Schedule 20095749625 20099092454 66800156025 66811799974 :=
  .leaf slice bounds.1

end Direct300.S5738
