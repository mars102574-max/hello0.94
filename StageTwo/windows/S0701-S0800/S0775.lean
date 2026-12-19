import Direct300.Schedule

namespace Direct300.S0775

def slice : Slice := ⟨2983866709, 2987524801, 9012886963, 9024518934, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228631 := by decide +kernel

def plan : Schedule 2983866709 2987524801 9012886963 9024518934 :=
  .leaf slice bounds.1

end Direct300.S0775
