"""Inclusive end line : scope : lexical category : role. See README for the keys."""

CATEGORIES = dict(S="setup", Z="audit", C="specification", M="model", R="representation",
                  I="invariant", L="domain", P="proof", T="adapter", H="hint")
BLOCKS = {
    "AccumulatorPublic":
        "11:*:S:setup 15:*:M:public 20:*:L:public 48:*:C:public 49:*:S:setup",
    "AccumulatorClient":
        "12:*:S:setup 61:*:T:client 69:*:R:client 72:*:S:setup 89:*:P:client "
        "92:*:T:client 97:*:P:client 100:*:S:setup 104:*:T:client 125:*:P:client "
        "127:*:S:setup 135:*:M:client 137:*:S:setup 145:*:I:client 153:*:P:client "
        "162:*:C:client 211:*:P:client 241:X:P:controls 265:*:C:public 268:*:T:client "
        "273:*:C:public 275:*:S:setup 280:*:C:client 327:*:P:client 340:*:P:adequacy "
        "343:*:C:client 347:*1:C:client 357:*1:P:client 361:*2:C:client 372:*2:P:client "
        "380:X:Z:audit 381:*:S:setup",
    "AccumulatorBindings":
        "18:*:S:setup 67:*:T:reselection 76:*:P:reselection "
        "77:A1:T:reselection 78:D1:T:reselection 79:A2:T:reselection 81:D2:T:reselection "
        "86:A1:P:reselection 91:D1:P:reselection 96:A2:P:reselection 101:D2:P:reselection "
        "102:A1:T:reselection 103:D1:T:reselection 104:A2:T:reselection 106:D2:T:reselection "
        "123:X:P:controls 128:*:C:public 131:A1:T:link 134:D1:T:link "
        "137:A2:T:link 140:D2:T:link 146:X:T:unused 156:X:Z:audit 157:*:S:setup",
    "Accumulator":
        "14:AC:S:setup 18:A:T:reselection 20:AC:T:reselection 28:A:P:reselection "
        "53:X:T:standalone 78:AC:R:representation 80:AC:S:setup 95:X:P:standalone "
        "101:A:R:representation 177:X:P:standalone 186:A:P:effects 194:AC:P:effects "
        "198:AC:S:setup 211:AC:R:representation 213:AC:S:setup 226:AC:P:effects "
        "249:A:P:effects 286:X:P:standalone 290:A:P:reselection 322:X:P:standalone "
        "332:X:P:controls 344:X:Z:audit 346:AC:S:setup",
    "AccumulatorMethods":
        "15:A:S:setup 42:A:P:operation 79:A:P:realization-laws 82:A:T:realization-laws "
        "85:X:Z:audit 86:A:S:setup",
    "AccumulatorLifetime":
        "14:AC:S:setup 30:AC:R:representation 33:AC:S:setup 42:AC:P:construction "
        "45:AC:R:representation 116:AC:P:cleanup 139:A:P:publication 156:AC:P:cleanup "
        "169:A:T:lifetime 176:X:Z:audit 177:AC:S:setup",
    "AccumulatorLink":
        "12:A:S:setup 17:A1:P:construction 22:A2:P:construction 25:A1:T:lifetime "
        "28:A2:T:lifetime 31:X:Z:audit 32:A1:C:link 34:A1:T:link 35:A2:C:link 37:A2:T:link "
        "40:A1:T:adequacy 43:A2:T:adequacy 44:A1:T:adequacy 46:A2:T:adequacy "
        "50:X:Z:audit 51:A:S:setup",
    "AlternativeModel":
        "13:D:S:setup 21:D:T:reselection 31:D:P:reselection 56:D:R:representation "
        "60:D:S:setup 76:D:R:representation 78:D:S:setup",
    "AlternativeProvider":
        "7:D:S:setup 29:D:T:reselection 35:D:R:representation 36:D:S:setup 59:D:P:operation "
        "65:D:R:representation 76:D:P:operation 86:D:T:operation 88:D:S:setup 143:D:P:operation "
        "164:D:P:effects 170:D:S:setup 227:D:P:effects 272:D:P:realization-laws "
        "275:D:T:realization-laws 282:X:Z:audit 284:D:S:setup",
    "AccumulatorAlternativeLifetime":
        "14:D:S:setup 31:D:R:representation 34:D:S:setup 43:D:P:construction "
        "54:D:R:representation 143:D:P:cleanup 171:D:P:publication 192:D:P:cleanup "
        "205:D:T:lifetime 212:X:Z:audit 213:D:S:setup",
    "AccumulatorAlternativeLink":
        "11:D:S:setup 16:D1:P:construction 21:D2:P:construction 25:D1:T:lifetime "
        "29:D2:T:lifetime 32:X:Z:audit 33:D1:C:link 35:D1:T:link 36:D2:C:link 38:D2:T:link "
        "41:D1:T:adequacy 44:D2:T:adequacy 45:D1:T:adequacy 47:D2:T:adequacy "
        "51:X:Z:audit 52:D:S:setup",
    "AccumulatorWitness":
        "13:AD:S:setup 16:A1:P:witness 19:A2:P:witness 22:D1:P:witness 25:D2:P:witness "
        "29:X:Z:audit 30:AD:S:setup",
    "AccumulatorResults":
        "9:AD:S:setup 12:A1:P:outcome 15:D1:P:outcome 18:A2:P:outcome 21:D2:P:outcome "
        "37:X:P:controls 43:X:Z:audit 44:AD:S:setup",
    "AccumulatorDeps": "77:X:Z:audit",
    "EqualProvider":
        "12:C:S:setup 20:C:T:reselection 30:C:P:reselection 34:C:M:representation "
        "36:C:R:representation 50:C:L:contract-implications 52:C:S:setup 58:C:P:operation "
        "61:C:R:representation 83:C:P:operation 115:C:P:effects 158:C:P:realization-laws "
        "161:C:T:realization-laws 173:X:Z:audit 174:C:S:setup",
    "EqualBindings":
        "10:C:S:setup 11:C1:T:reselection 13:C2:T:reselection 18:C1:P:reselection "
        "23:C2:P:reselection 24:C1:T:reselection 26:C2:T:reselection 32:X:P:comparison "
        "35:C1:T:link 38:C2:T:link 45:X:Z:audit 46:C:S:setup",
    "EqualLifetime":
        "14:C:S:setup 38:C:P:construction 40:C:S:setup 62:C:P:publication "
        "76:C:T:lifetime 79:X:Z:audit 80:C:S:setup",
    "EqualLink":
        "11:C:S:setup 30:C:H:construction 35:C1:P:construction 40:C2:P:construction "
        "43:C1:T:lifetime 46:C2:T:lifetime 47:C1:C:link 49:C1:T:link 50:C2:C:link 52:C2:T:link "
        "55:C1:T:adequacy 58:C2:T:adequacy 59:C1:T:adequacy 61:C2:T:adequacy "
        "71:X:Z:audit 72:C:S:setup",
    "EqualWitness":
        "10:C:S:setup 13:C1:P:witness 16:C2:P:witness 18:X:Z:audit 19:C:S:setup",
    "EqualResults":
        "10:C:S:setup 13:C1:P:outcome 16:C2:P:outcome 26:X:P:comparison "
        "106:X:P:controls 117:X:Z:audit 118:C:S:setup",
    "EqualAudit": "46:X:Z:audit",
}
