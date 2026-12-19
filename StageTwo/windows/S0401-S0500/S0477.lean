import Direct300.Schedule

namespace Direct300.S0477

def slice : Slice := ⟨1881985048, 1885729446, 5546560015, 5558191984, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234025 := by decide +kernel

def plan : Schedule 1881985048 1885729446 5546560015 5558191984 :=
  .leaf slice bounds.1

end Direct300.S0477
