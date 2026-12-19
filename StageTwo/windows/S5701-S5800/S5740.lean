import Direct300.Schedule

namespace Direct300.S5740

def slice : Slice := ⟨20102435257, 20105778036, 66823443922, 66835087874, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208924 := by decide +kernel

def plan : Schedule 20102435257 20105778036 66823443922 66835087874 :=
  .leaf slice bounds.1

end Direct300.S5740
