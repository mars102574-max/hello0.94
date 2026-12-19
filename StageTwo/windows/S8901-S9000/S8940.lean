import Direct300.Schedule

namespace Direct300.S8940

def slice : Slice := ⟨30689837333, 30693116720, 104084082023, 104095725969, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204962 := by decide +kernel

def plan : Schedule 30689837333 30693116720 104084082023 104095725969 :=
  .leaf slice bounds.1

end Direct300.S8940
