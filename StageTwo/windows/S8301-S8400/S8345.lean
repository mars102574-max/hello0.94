import Direct300.Schedule

namespace Direct300.S8345

def slice : Slice := ⟨28735747128, 28739036215, 97155932126, 97167576076, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205568 := by decide +kernel

def plan : Schedule 28735747128 28739036215 97155932126 97167576076 :=
  .leaf slice bounds.1

end Direct300.S8345
