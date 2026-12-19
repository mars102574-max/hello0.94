import Direct300.Schedule

namespace Direct300.S8939

def slice : Slice := ⟨30686557929, 30689837333, 104072438073, 104084082023, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204963 := by decide +kernel

def plan : Schedule 30686557929 30689837333 104072438073 104084082023 :=
  .leaf slice bounds.1

end Direct300.S8939
