import Direct300.Schedule

namespace Direct300.S0774

def slice : Slice := ⟨2980208393, 2983866709, 9001254994, 9012886963, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228645 := by decide +kernel

def plan : Schedule 2980208393 2983866709 9001254994 9012886963 :=
  .leaf slice bounds.1

end Direct300.S0774
