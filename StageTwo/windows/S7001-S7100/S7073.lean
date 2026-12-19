import Direct300.Schedule

namespace Direct300.S7073

def slice : Slice := ⟨24537505396, 24540818002, 82344828482, 82356472431, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207038 := by decide +kernel

def plan : Schedule 24537505396 24540818002 82344828482 82356472431 :=
  .leaf slice bounds.1

end Direct300.S7073
