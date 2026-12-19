import Direct300.Schedule

namespace Direct300.S4574

def slice : Slice := ⟨16186052945, 16189429147, 53246598914, 53258242864, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211013 := by decide +kernel

def plan : Schedule 16186052945 16189429147 53246598914 53258242864 :=
  .leaf slice bounds.1

end Direct300.S4574
