import Direct300.Schedule

namespace Direct300.S3583

def slice : Slice := ⟨12822601679, 12826014875, 41706609756, 41718254768, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213325 := by decide +kernel

def plan : Schedule 12822601679 12826014875 41706609756 41718254768 :=
  .leaf slice bounds.1

end Direct300.S3583
