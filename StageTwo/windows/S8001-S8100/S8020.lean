import Direct300.Schedule

namespace Direct300.S8020

def slice : Slice := ⟨27665884472, 27669179179, 93371648567, 93383292518, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205920 := by decide +kernel

def plan : Schedule 27665884472 27669179179 93371648567 93383292518 :=
  .leaf slice bounds.1

end Direct300.S8020
