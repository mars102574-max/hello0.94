import Direct300.Schedule

namespace Direct300.S7061

def slice : Slice := ⟨24497752541, 24501065390, 82205101090, 82216745038, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207054 := by decide +kernel

def plan : Schedule 24497752541 24501065390 82205101090 82216745038 :=
  .leaf slice bounds.1

end Direct300.S7061
