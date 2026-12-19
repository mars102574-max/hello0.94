import Direct300.Schedule

namespace Direct300.S5876

def slice : Slice := ⟨20556821942, 20560161310, 68407021041, 68418664991, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208711 := by decide +kernel

def plan : Schedule 20556821942 20560161310 68407021041 68418664991 :=
  .leaf slice bounds.1

end Direct300.S5876
