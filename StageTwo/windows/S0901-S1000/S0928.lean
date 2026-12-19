import Direct300.Schedule

namespace Direct300.S0928

def slice : Slice := ⟨3541115880, 3544742906, 10792578313, 10804210282, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226690 := by decide +kernel

def plan : Schedule 3541115880 3544742906 10792578313 10804210282 :=
  .leaf slice bounds.1

end Direct300.S0928
