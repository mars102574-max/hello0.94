import Direct300.Schedule

namespace Direct300.S8019

def slice : Slice := ⟨27662589748, 27665884472, 93360004617, 93371648567, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205921 := by decide +kernel

def plan : Schedule 27662589748 27665884472 93360004617 93371648567 :=
  .leaf slice bounds.1

end Direct300.S8019
