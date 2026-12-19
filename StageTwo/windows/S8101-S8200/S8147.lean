import Direct300.Schedule

namespace Direct300.S8147

def slice : Slice := ⟨28084171619, 28087464101, 94850430143, 94862074093, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205781 := by decide +kernel

def plan : Schedule 28084171619 28087464101 94850430143 94862074093 :=
  .leaf slice bounds.1

end Direct300.S8147
