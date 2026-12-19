import Direct300.Schedule

namespace Direct300.S2147

def slice : Slice := ⟨7869388449, 7872881178, 24984376218, 24996021227, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218296 := by decide +kernel

def plan : Schedule 7869388449 7872881178 24984376218 24996021227 :=
  .leaf slice bounds.1

end Direct300.S2147
