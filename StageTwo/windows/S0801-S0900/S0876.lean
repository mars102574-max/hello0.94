import Direct300.Schedule

namespace Direct300.S0876

def slice : Slice := ⟨3352251206, 3355888119, 10187715894, 10199347864, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227308 := by decide +kernel

def plan : Schedule 3352251206 3355888119 10187715894 10199347864 :=
  .leaf slice bounds.1

end Direct300.S0876
