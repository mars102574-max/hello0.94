import Direct300.Schedule

namespace Direct300.S9084

def slice : Slice := ⟨31161908415, 31165185561, 105760810737, 105772454687, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204822 := by decide +kernel

def plan : Schedule 31161908415 31165185561 105760810737 105772454687 :=
  .leaf slice bounds.1

end Direct300.S9084
