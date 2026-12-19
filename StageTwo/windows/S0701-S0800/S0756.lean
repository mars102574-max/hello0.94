import Direct300.Schedule

namespace Direct300.S0756

def slice : Slice := ⟨2914319952, 2917982364, 8791879539, 8803511509, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228901 := by decide +kernel

def plan : Schedule 2914319952 2917982364 8791879539 8803511509 :=
  .leaf slice bounds.1

end Direct300.S0756
