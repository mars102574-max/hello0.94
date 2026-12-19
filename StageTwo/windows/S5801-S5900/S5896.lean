import Direct300.Schedule

namespace Direct300.S5896

def slice : Slice := ⟨20623604608, 20626943482, 68639900032, 68651543982, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208680 := by decide +kernel

def plan : Schedule 20623604608 20626943482 68639900032 68651543982 :=
  .leaf slice bounds.1

end Direct300.S5896
