import Direct300.Schedule

namespace Direct300.S7017

def slice : Slice := ⟨24351967038, 24355280783, 81692767314, 81704411263, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207110 := by decide +kernel

def plan : Schedule 24351967038 24355280783 81692767314 81704411263 :=
  .leaf slice bounds.1

end Direct300.S7017
