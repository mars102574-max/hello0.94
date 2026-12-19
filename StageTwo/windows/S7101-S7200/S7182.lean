import Direct300.Schedule

namespace Direct300.S7182

def slice : Slice := ⟨24898460954, 24901771372, 83614018965, 83625662916, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206902 := by decide +kernel

def plan : Schedule 24898460954 24901771372 83614018965 83625662916 :=
  .leaf slice bounds.1

end Direct300.S7182
