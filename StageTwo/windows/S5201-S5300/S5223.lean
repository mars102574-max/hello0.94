import Direct300.Schedule

namespace Direct300.S5223

def slice : Slice := ⟨18370701898, 18374058491, 60803522080, 60815166030, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209788 := by decide +kernel

def plan : Schedule 18370701898 18374058491 60803522080 60815166030 :=
  .leaf slice bounds.1

end Direct300.S5223
