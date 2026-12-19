import Direct300.Schedule

namespace Direct300.S7559

def slice : Slice := ⟨26145102943, 26148406059, 88003787892, 88015431842, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206445 := by decide +kernel

def plan : Schedule 26145102943 26148406059 88003787892 88015431842 :=
  .leaf slice bounds.1

end Direct300.S7559
