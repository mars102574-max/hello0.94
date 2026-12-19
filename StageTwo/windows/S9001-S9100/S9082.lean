import Direct300.Schedule

namespace Direct300.S9082

def slice : Slice := ⟨31155354077, 31158631254, 105737522837, 105749166789, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204824 := by decide +kernel

def plan : Schedule 31155354077 31158631254 105737522837 105749166789 :=
  .leaf slice bounds.1

end Direct300.S9082
